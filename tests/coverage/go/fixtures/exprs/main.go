package main

import "example.com/fx/hit"

type I interface{ M() }

type J interface{ N() }

type T struct{ f F }

func (T) M() { hit.H("T.M") }

func (T) N() { hit.H("T.N") }

func (t *T) PM() { hit.H("T.PM") }

func (t T) Self() T { return t }

type U struct{}

func (U) M() { hit.H("U.M") }

type F struct{}

func (F) M() { hit.H("F.M") }

func mkT() T { return T{} }

func helper() int { hit.H("helper"); return 1 }

type Opts struct{ helper int }

func operands() {
	t := T{}
	(t).M() // @ operands-1 T.M=exact U.M=absent
}

func literals() {
	t := T{} // @ struct-literals-1 T=listed
	_ = t
	o := Opts{helper: 2} // @ struct-literals-2 helper=absent
	_ = o
	xs := []T{{}}
	xs[0].M() // @ array-literals-1 T.M=exact U.M=absent
	m := map[string]*U{"a": {}}
	m["a"].M() // @ map-literals-1 U.M=exact T.M=absent
	for _, x := range []*U{{}, {}} {
		x.M() // @ elision-1 U.M=exact T.M=absent
	}
}

func funcLits() {
	func(u U) {
		u.M() // @ func-literal-1 U.M=exact T.M=absent
	}(U{})
	t := T{}
	func() {
		t.M() // @ func-literal-2 T.M=exact U.M=absent
	}()
	g := func() U { return U{} }
	g().M() // @ func-literal-3 U.M=exact T.M=absent
}

func primary() {
	mkT().f.M() // @ primary-1 F.M=exact T.M=absent
	t := T{}
	t.Self().Self().M() // @ primary-2 T.M=exact U.M=absent
}

type Holder struct{ f F }

type C struct{ T }

type B struct{ C }

type Outer struct{ T }

func (Outer) M() { hit.H("Outer.M") }

type SI struct{ I }

type EH struct{ Holder }

type EP struct{ *T }

func selectors() {
	p := &Holder{}
	p.f.M() // @ selectors-1 F.M=exact T.M=absent
	var b B
	b.M() // @ selectors-2 T.M=exact U.M=absent
	var o Outer
	o.M() // @ selectors-3 Outer.M=exact T.M=absent
	s := SI{U{}}
	s.M() // @ selectors-4 I.M=exact U.M=hierarchy
	var e EH
	e.f.M() // @ selectors-5 F.M=exact T.M=absent
	po := &EP{&T{}}
	po.M() // @ selectors-6 T.M=exact U.M=absent
}

func methodExprs() {
	t := T{}
	T.M(t) // @ method-expr-1 T.M=exact U.M=absent
	(*T).PM(&t) // @ method-expr-2 T.PM=exact
	I.M(U{}) // @ method-expr-3 I.M=exact U.M=hierarchy
}

func call(f func()) { f() }

func methodValues() {
	t := T{}
	f := t.M // @ method-value-1 T.M=exact U.M=absent
	f()
	call(t.N) // @ method-value-2 T.N=exact
	var i I = U{}
	g := i.M // @ method-value-3 I.M=exact U.M=hierarchy
	g()
}

func index() {
	p := &[2]T{}
	p[0].M() // @ index-1 T.M=exact U.M=absent
	m := map[string]U{"k": {}}
	v, ok := m["k"]
	_ = ok
	v.M() // @ index-2 U.M=exact T.M=absent
}

func slicing() {
	ts := []T{{}, {}}
	ts[1:][0].M() // @ simple-slice-1 T.M=exact U.M=absent
	arr := [2]U{}
	arr[:][0].M() // @ simple-slice-1 U.M=exact T.M=absent
	ts[0:1:1][0].M() // @ full-slice-1 T.M=exact U.M=absent
}

func assertions(i I) {
	i.(T).M() // @ type-assert-1 T.M=exact U.M=absent I.M=absent
	if u, ok := i.(U); !ok {
		u = U{}
		u.M() // @ type-assert-2 U.M=exact T.M=absent
	}
	if u, ok := i.(U); ok {
		u.M() // @ type-assert-2 U.M=exact T.M=absent
	}
	var a any = T{}
	a.(J).N() // @ type-assert-3 J.N=exact T.N=hierarchy
}

func calls() {
	mkT().M() // @ calls-1 T.M=exact U.M=absent
	ts := []T{{}}
	ts[0].PM() // @ calls-2 T.PM=exact
}

func vf(ts ...T) {
	ts[0].M() // @ variadic-1 T.M=exact U.M=absent
}

func address() {
	t := T{}
	(&t).PM() // @ address-1 T.PM=exact
	p := &U{}
	(*p).M() // @ address-1 U.M=exact T.M=absent
}

type T2 T

func conversions() {
	var x T2
	T(x).M() // @ conversions-1 T.M=exact U.M=absent
	p := &T{}
	(*T)(p).PM() // @ conversions-2 T.PM=exact
	I(U{}).M() // @ conversions-3 I.M=exact U.M=hierarchy
	ts := []U{{}}
	[1]U(ts)[0].M() // @ conversions-4 U.M=exact T.M=absent
}

func main() {
	operands()
	literals()
	funcLits()
	primary()
	selectors()
	methodExprs()
	methodValues()
	index()
	slicing()
	assertions(T{})
	calls()
	vf(T{})
	vf([]T{{}}...) // @ variadic-2 vf=exact
	address()
	conversions()
	_ = helper()
}
