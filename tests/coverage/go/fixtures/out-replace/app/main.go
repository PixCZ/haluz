package main

import "example.com/libr"

func Greet() {}

func main() {
	libr.Greet() // @ replace-1 libr/libr.go+Greet=exact app/main.go+Greet=absent
}
