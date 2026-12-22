package main

import (
	"iter"
	"sync"

	"example.com/fx/hit"
)

type I interface{ M() }

type J interface{ N() }

type T struct{}

func (T) M() { hit.H("T.M") }

func (T) N() { hit.H("T.N") }

type U struct{}

func (U) M() { hit.H("U.M") }

type D int

func (D) M() { hit.H("D.M") }

func mkT() T { return T{} }

func ifs(x I) {
	if t, ok := x.(T); ok {
		t.M() // @ if-1 T.M=exact U.M=absent
	} else {
		t.M() // @ if-1 T.M=exact U.M=absent
	}
}

func switches(i I) {
	switch t := mkT(); {
	default:
		t.M() // @ expr-switch-1 T.M=exact U.M=absent
	}
	switch v := i.(type) {
	case T:
		v.M() // @ type-switch-1 T.M=exact U.M=absent
	case U, D:
		v.M() // @ type-switch-2 I.M=exact U.M=hierarchy D.M=hierarchy
	default:
		v.M() // @ type-switch-2 I.M=exact
	}
	var a any = T{}
	switch v := a.(type) {
	case J:
		v.N() // @ type-switch-4 J.N=exact T.N=hierarchy
	}
}

func seq() iter.Seq[T] {
	return func(yield func(T) bool) { yield(T{}) }
}

func seq2() iter.Seq2[int, U] {
	return func(yield func(int, U) bool) { yield(0, U{}) }
}

func raw(yield func(U) bool) { yield(U{}) }

func loops() {
	for t := mkT(); ; {
		t.M() // @ for-clause-1 T.M=exact U.M=absent
		break
	}
	for _, u := range []U{{}} {
		u.M() // @ for-range-1 U.M=exact T.M=absent
	}
	for k := range map[T]int{{}: 1} {
		k.M() // @ for-range-2 T.M=exact U.M=absent
	}
	ch := make(chan U, 1)
	ch <- U{}
	close(ch)
	for c := range ch {
		c.M() // @ for-range-3 U.M=exact T.M=absent
	}
	for t := range seq() {
		t.M() // @ for-range-4 T.M=exact U.M=absent
	}
	for _, u := range seq2() {
		u.M() // @ for-range-4 U.M=exact T.M=absent
	}
	for u := range raw {
		u.M() // @ for-range-6 U.M=exact T.M=absent
	}
	arr := [1]T{}
	for _, t := range &arr {
		t.M() // @ for-range-1 T.M=exact U.M=absent
	}
}

func goes() {
	var wg sync.WaitGroup
	wg.Add(1)
	t := T{}
	go t.M() // @ go-1 T.M=exact U.M=absent
	go func() { defer wg.Done() }()
	wg.Wait()
}

func selects() {
	ch := make(chan U, 1)
	ch <- U{}
	select {
	case v := <-ch:
		v.M() // @ select-1 U.M=exact T.M=absent
	}
}

func named() (t T) {
	t.M() // @ return-1 T.M=exact U.M=absent
	return
}

func defers() {
	t := T{}
	defer t.M() // @ defer-1 T.M=exact U.M=absent
}

func assigns() {
	var i I
	i = T{}
	i.M() // @ assignment-1 I.M=exact T.M=hierarchy
}

func builtins() {
	xs := append([]T{}, T{})
	xs[0].M() // @ append-1 T.M=exact U.M=absent
	m := make(map[string]U)
	m["a"] = U{}
	m["a"].M() // @ make-1 U.M=exact T.M=absent
	s := make([]*T, 1)
	s[0] = &T{}
	s[0].M() // @ make-1 T.M=exact U.M=absent
	p := new(U)
	p.M() // @ new-1 U.M=exact T.M=absent
	min(D(1), D(2)).M() // @ min-max-1 D.M=exact T.M=absent
}

func main() {
	ifs(T{})
	switches(T{})
	switches(U{})
	switches(D(0))
	loops()
	goes()
	selects()
	named()
	defers()
	assigns()
	builtins()
}
