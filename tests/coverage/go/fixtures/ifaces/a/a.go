package a

import "example.com/fx/hit"

type T struct{}

func (T) M() { hit.H("a/a.go T.M") }
