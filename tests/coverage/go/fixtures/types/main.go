package main

import (
	"example.com/fx/hit"
	"example.com/fx/lib"
)

type V1 struct{}

func (V1) M() { hit.H("V1.M") }

type V2 struct{}

func (V2) M() { hit.H("V2.M") }

type VI interface{ M() }

func variables() {
	var a V1
	a.M() // @ variables-1 V1.M=exact V2.M=absent
	var i VI = V2{}
	i.M() // @ variables-2 V2.M=hierarchy V1.M=hierarchy VI.M=exact
}

func typenames() {
	var q lib.Q
	q.M() // @ types-1 Q.M=exact V1.M=absent
	var p (V1)
	p.M() // @ types-2 V1.M=exact Q.M=absent
}

type A1 struct{}

func (A1) M() { hit.H("A1.M") }

func arrays() {
	var xs [2]A1
	xs[0].M() // @ array-1 A1.M=exact V1.M=absent
	ys := [...]A1{{}, {}}
	ys[1].M() // @ array-1 A1.M=exact V1.M=absent
}

type S1 struct{}

func (S1) M() { hit.H("S1.M") }

func slices() {
	var xs []*S1
	xs = append(xs, &S1{})
	xs[0].M() // @ slice-1 S1.M=exact V1.M=absent
}

type F1 struct{}

func (F1) M() { hit.H("F1.M") }

type Holder struct {
	f F1
	g *F1
}

type Emb struct{ F1 }

type EmbP struct{ *F1 }

type EmbQ struct{ lib.Base }

func structs() {
	var h Holder
	h.f.M() // @ struct-1 F1.M=exact V1.M=absent
	h.g = &F1{}
	h.g.M() // @ struct-1 F1.M=exact
	var e Emb
	e.M() // @ struct-2 F1.M=exact V1.M=absent
	ep := EmbP{&F1{}}
	ep.M() // @ struct-3 F1.M=exact V1.M=absent
	var eq EmbQ
	eq.Promoted() // @ struct-4 Base.Promoted=exact
	e.F1.M() // @ struct-5 F1.M=exact V1.M=absent
}

type P1 struct{}

func (P1) M() { hit.H("P1.M") }

func pointers() {
	p := &P1{}
	p.M() // @ pointer-1 P1.M=exact V1.M=absent
	var pp *P1 = p
	pp.M() // @ pointer-1 P1.M=exact
}

func Fn() { hit.H("Fn") }

type FnHolder struct{ Fn func() }

func funcs(Fn func()) {
	Fn() // @ function-1 Fn=absent
	h := FnHolder{Fn: func() {}}
	h.Fn() // @ function-2 Fn=absent
}

type K1 struct{}

func (K1) M() { hit.H("K1.M") }

func maps() {
	m := map[string]K1{"a": {}}
	m["a"].M() // @ map-1 K1.M=exact V1.M=absent
	mp := map[K1]*V1{{}: {}}
	for k, v := range mp {
		k.M() // @ map-2 K1.M=exact V1.M=absent
		v.M() // @ map-2 V1.M=exact K1.M=absent
	}
}

type C1 struct{}

func (C1) M() { hit.H("C1.M") }

func chans() {
	ch := make(chan C1, 1)
	ch <- C1{}
	(<-ch).M() // @ channel-1 C1.M=exact V1.M=absent
	var ro <-chan C1 = ch
	ch <- C1{}
	(<-ro).M() // @ channel-1 C1.M=exact V1.M=absent
	ch <- C1{}
	v, ok := <-ro
	_ = ok
	v.M() // @ receive-1 C1.M=exact V1.M=absent
}

func main() {
	variables()
	typenames()
	arrays()
	slices()
	structs()
	pointers()
	funcs(func() {})
	maps()
	chans()
	Fn()
}
