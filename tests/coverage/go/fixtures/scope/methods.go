package main

import "example.com/fx/hit"

func (T) M() { hit.H("T.M") } // @ source-file-organization-1 T.M=def
