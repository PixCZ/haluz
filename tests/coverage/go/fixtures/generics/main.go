package main

import "example.com/fx/hit"

type I interface{ M() }

type T struct{}

func (T) M() { hit.H("T.M") }

type U struct{}

func (U) M() { hit.H("U.M") }

type Y struct{}

func (Y) M(int) { hit.H("Y.M") }

func named[P I](p P) {
	p.M() // @ type-param-1 I.M=exact T.M=hierarchy satisfying-1 Y.M=absent
}

func inline[P interface{ M() }](p P) {
	p.M() // @ constraint-1 T.M=hierarchy I.M=absent
}

func core[S ~[]E, E I](s S) {
	s[0].M() // @ constraint-2 I.M=exact T.M=hierarchy
}

type List[E any] struct{ items []E }

func (l *List[E]) Push(e E) { hit.H("List.Push"); l.items = append(l.items, e) }

func (l *List[E]) Get() E { return l.items[0] }

func NewList[E any]() *List[E] { return &List[E]{} }

func Map[E, R any](xs []E, f func(E) R) []R { // @ instantiation-4 Map=def
	hit.H("Map")
	var out []R
	for _, x := range xs {
		out = append(out, f(x))
	}
	return out
}

func instantiations() {
	_ = Map[int, string]([]int{1}, func(int) string { return "" }) // @ instantiation-1 Map=exact
	_ = Map[int]([]int{1}, func(int) string { return "" }) // @ instantiation-1 Map=exact
	l := NewList[T]()
	l.Push(T{}) // @ instantiation-3 List.Push=exact
	lit := List[int]{}
	lit.Push(1) // @ instantiation-3 List.Push=exact
	f := Map[int, int] // @ instantiation-4 Map=listed
	_ = f
}

func Id[P any](p P) P { return p }

func First[E any](s []E) E { return s[0] }

type Point []int32

func (Point) String() string { hit.H("Point.String"); return "" }

func Scale[S ~[]E, E ~int32](s S, c E) S { return s }

func Get[V any](m map[string]V) V { return m["a"] }

type Box[V any] struct{ v V }

func Unbox[V any](b *Box[V]) V { return b.v }

func inference() {
	t := T{}
	Id(t).M() // @ inference-1 T.M=exact U.M=absent
	First([]U{{}}).M() // @ inference-2 U.M=exact T.M=absent
	_ = Scale(Point{1}, 2).String() // @ inference-3 Point.String=exact
	Get(map[string]T{"a": {}}).M() // @ unification-1 T.M=exact U.M=absent
	Unbox(&Box[U]{}).M() // @ unification-2 U.M=exact T.M=absent
}

type Stack struct{ List[T] }

type Pair[K, V any] struct {
	k K
	v V
}

func substitution() {
	var s Stack
	s.Push(T{}) // @ struct-6 List.Push=exact
	p := Pair[int, U]{}
	p.v.M() // @ instantiation-5 U.M=exact T.M=absent
	var l List[U]
	l.Push(U{})
	l.Get().M() // @ instantiation-6 U.M=exact T.M=absent
}

func main() {
	named(T{})
	inline(U{})
	core([]I{T{}})
	instantiations()
	inference()
	substitution()
	Y{}.M(1)
}
