package main

import (
	"errors"

	"example.com/fx/hit"
	"example.com/fx/lib"
)

type Dur int

func (Dur) M() { hit.H("Dur.M") }

const c Dur = 5

const (
	A Dur = iota
	B
)

func consts() {
	c.M() // @ const-1 Dur.M=exact T.M=absent
	B.M() // @ const-2 Dur.M=exact T.M=absent
}

type T struct{ f F }

func (T) M() { hit.H("T.M") }

type F struct{}

func (F) M() { hit.H("F.M") }

type AT = T

type LQ = lib.Q

type List[E any] struct{ items []E }

func (l *List[E]) Push(e E) { hit.H("List.Push"); l.items = append(l.items, e) } // @ typedef-4 List.Push=def

func (l *List[X]) Pop() { hit.H("List.Pop") } // @ method-decl-4 List.Pop=def

type Lst[E any] = List[E]

type PT = *T

func aliases() {
	var a AT
	a.M() // @ alias-1 T.M=exact F.M=absent
	var q LQ
	q.M() // @ alias-2 Q.M=exact T.M=absent
	var l Lst[int]
	l.Push(1) // @ alias-3 List.Push=exact
	var p PT = &T{}
	p.M() // @ alias-1 T.M=exact F.M=absent
}

type Def T

func (Def) M() { hit.H("Def.M") }

type I interface{ M() }

type J I

type Def2 T

func typedefs() {
	var d Def
	d.M() // @ typedef-1 Def.M=exact T.M=absent
	var j J = T{}
	j.M() // @ typedef-2 I.M=exact T.M=hierarchy
	var d2 Def2
	d2.f.M() // @ typedef-3 F.M=exact T.M=absent
	var l List[string]
	l.Push("x") // @ typedef-4 List.Push=exact
	l.Pop() // @ method-decl-4 List.Pop=exact
}

func mkT() T { return T{} }

func mkTE() (T, error) { return T{}, nil }

func mkF() F { return F{} }

func vars() {
	var x T
	x.M() // @ var-1 T.M=exact F.M=absent
	var y = mkT()
	y.M() // @ var-2 T.M=exact F.M=absent
	var a, b = T{}, F{}
	b.M() // @ var-3 F.M=exact T.M=absent
	_ = a
	var u, v T
	v.M() // @ var-4 T.M=exact F.M=absent
	_ = u
	var t, err = mkTE()
	t.M() // @ var-5 T.M=exact F.M=absent
	_ = err
}

func shorts() {
	x := T{}
	x.M() // @ short-var-1 T.M=exact F.M=absent
	p := &F{}
	p.M() // @ short-var-1 F.M=exact T.M=absent
	r := mkF()
	r.M() // @ short-var-1 F.M=exact T.M=absent
	t, err := mkTE()
	t.M() // @ short-var-4 T.M=exact F.M=absent
	var i I = F{}
	i, n := T{}, 1
	i.M() // @ short-var-5 I.M=exact T.M=hierarchy
	_, _ = n, err
	k, m := F{}, T{}
	m.M() // @ short-var-6 T.M=exact F.M=absent
	_ = k
}

func helper() { hit.H("helper") } // @ function-decl-1 helper=def

func asm() // @ function-decl-2 asm=def

func Map[E, R any](xs []E, f func(E) R) []R { // @ function-decl-3 Map=def
	hit.H("Map")
	var out []R
	for _, x := range xs {
		out = append(out, f(x))
	}
	return out
}

func (t *T) PM() { hit.H("T.PM") } // @ method-decl-1 T.PM=def

func (T) N() { hit.H("T.N") } // @ method-decl-1 T.N=def

func methods() {
	var t T
	t.PM() // @ method-decl-1 T.PM=exact
	t.N() // @ method-decl-1 T.N=exact
	var d Dur
	d.M() // @ method-decl-3 Dur.M=exact T.M=absent
}

func main() {
	consts()
	aliases()
	typedefs()
	vars()
	shorts()
	helper() // @ function-decl-1 helper=exact
	_ = Map([]int{1}, func(int) int { return 0 }) // @ function-decl-3 Map=exact
	methods()
	_ = errors.New
}
