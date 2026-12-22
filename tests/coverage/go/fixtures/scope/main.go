package main

import (
	. "example.com/fx/dotted"
	"example.com/fx/gofoo"
	"example.com/fx/lib2/v2"
	"example.com/fx/one"
	q "example.com/fx/two"
)

func blocks() {
	x := T{}
	{
		x := U{}
		x.M() // @ blocks-1 U.M=exact T.M=absent
	}
	x.M() // @ blocks-1 T.M=exact U.M=absent
}

func packageBlock() {
	helper() // @ scope-1 helper=exact
	var t T
	t.M() // @ source-file-organization-1 T.M=exact
}

func shadowFunc() {
	helper := func() {}
	helper() // @ scope-2 helper=absent
}

func shadowImport(one Lc) {
	one.Run() // @ scope-3 Lc.Run=exact one/one.go+Run=absent
}

func startsAfter() {
	pv.M() // @ scope-4 T.M=exact U.M=absent
	pv := U{}
	pv.M() // @ scope-4 U.M=exact T.M=absent
}

func Loop() {}

func labels() {
Loop:
	for range 2 {
		break Loop // @ label-1 Loop=absent
	}
}

func predeclared() {
	_ = min(3, 4) // @ predeclared-2 min=absent
}

func exported() {
	helper() // @ exported-1 one/one.go+helper=absent helper=exact
	one.Run() // @ qualified-1 one/one.go+Run=exact two/two.go+Run=absent
	q.Run() // @ import-1 two/two.go+Run=exact one/one.go+Run=absent
	Dotty() // @ import-2 Dotty=exact
	foo.Bar() // @ import-3 Bar=exact
	lib2.Baz() // @ import-4 Baz=exact
}

func main() {
	blocks()
	packageBlock()
	shadowFunc()
	shadowImport(Lc{})
	startsAfter()
	labels()
	predeclared()
	exported()
	fromA()
	fromB()
	one.Use()
	_ = one.Small()
	Loop()
}
