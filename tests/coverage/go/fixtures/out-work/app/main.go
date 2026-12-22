package main

import "example.com/liba"

func Hello() {}

func main() {
	liba.Hello() // @ work-1 liba/liba.go+Hello=exact app/main.go+Hello=absent
}
