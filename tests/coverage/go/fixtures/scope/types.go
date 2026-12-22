package main

import "example.com/fx/hit"

type T struct{}

type U struct{}

func (U) M() { hit.H("U.M") }

type Lc struct{}

func (Lc) Run() { hit.H("Lc.Run") }

type I interface{ M() }

var _ I = (*T)(nil) // @ blank-1 T=listed

func helper() { hit.H("helper") }

var pv T
