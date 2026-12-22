package b

import "example.com/fx/hit"

type T struct{}

func (T) M() { hit.H("b/b.go T.M") }
