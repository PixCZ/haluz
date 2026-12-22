package main

import p "example.com/fx/one"

func fromA() {
	p.Run() // @ scope-5 one/one.go+Run=exact two/two.go+Run=absent
}
