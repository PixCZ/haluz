package main

import (
	"example.com/fx/a"
	"example.com/fx/b"
	"example.com/fx/hit"
	"example.com/fx/lib"
)

type I interface{ M() }

type T1 struct{}

func (T1) M() { hit.H("T1.M") }

type T2 struct{}

func (T2) M() { hit.H("T2.M") }

func basic(i I) {
	i.M() // @ basic-1 I.M=exact T1.M=hierarchy T2.M=hierarchy
}

func literal(x interface{ M() }) {
	x.M() // @ basic-2 T1.M=hierarchy I.M=absent
}

type R interface{ Read() }

type W interface{ Write() }

type RW interface {
	R
	W
}

type File struct{}

func (File) Read() { hit.H("File.Read") }

func (File) Write() { hit.H("File.Write") }

type LR interface{ lib.Reader }

func embedded(rw RW, lr LR) {
	rw.Read() // @ embedded-iface-1 R.Read=exact File.Read=hierarchy
	lr.Read() // @ embedded-iface-1 Reader.Read=exact File.Read=hierarchy R.Read=absent
}

type Num interface {
	~int | ~int64
	M()
}

type D int

func (D) M() { hit.H("D.M") }

func general[P Num](p P) {
	p.M() // @ general-iface-1 Num.M=exact D.M=hierarchy T1.M=absent
}

type PT struct{}

func (*PT) M() { hit.H("PT.M") }

type Wrong struct{}

func (Wrong) M(int) { hit.H("Wrong.M") }

type I2 interface {
	M()
	N()
}

type Half struct{}

func (Half) M() { hit.H("Half.M") }

type Full struct{}

func (Full) M() { hit.H("Full.M") }

func (Full) N() {}

func implementing(i2 I2) {
	var i I = &PT{}
	i.M() // @ implementing-1 PT.M=hierarchy Wrong.M=absent
	i2.M() // @ implementing-2 Full.M=hierarchy Half.M=absent
}

type Emb struct{ *PT }

type EmbV struct{ PT }

func methodSets() {
	var i I = &T1{}
	i.M() // @ method-sets-1 T1.M=hierarchy
	i = Emb{&PT{}}
	i.M() // @ method-sets-2 PT.M=hierarchy
	i = &EmbV{}
	i.M() // @ method-sets-3 PT.M=hierarchy
}

type TS []T1

func underlying() {
	s := TS{{}}
	s[0].M() // @ underlying-1 T1.M=exact T2.M=absent
}

func identity() {
	var x a.T
	x.M() // @ identity-1 a/a.go+T.M=exact b/b.go+T.M=absent
	var y b.T
	y.M() // @ identity-1 b/b.go+T.M=exact a/a.go+T.M=absent
}

type Box struct{ i I }

func mkI() I { return T2{} }

func assignability() {
	var bx Box
	bx.i = T1{}
	bx.i.M() // @ assignability-1 T1.M=hierarchy I.M=exact
	mkI().M() // @ assignability-2 T2.M=hierarchy I.M=exact
}

type MyErr struct{}

func (MyErr) Error() string { hit.H("MyErr.Error"); return "e" }

func fail() error { return MyErr{} }

func errs() {
	err := fail()
	_ = err.Error() // @ errors-1 MyErr.Error=hierarchy
	var e2 error = MyErr{}
	_ = e2.Error() // @ errors-1 MyErr.Error=hierarchy
}

func main() {
	basic(T1{})
	literal(T2{})
	embedded(File{}, File{})
	general(D(1))
	implementing(Full{})
	methodSets()
	underlying()
	identity()
	assignability()
	errs()
	Wrong{}.M(1)
	Half{}.M()
	var _ I2 = Full{}
}
