package main

import p "example.com/fx/two"

func fromB() {
	p.Run() // @ scope-5 two/two.go+Run=exact one/one.go+Run=absent
}
