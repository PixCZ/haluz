// Test probe, not part of any example. Prints `HIT <marker> <call site>`, where the call site
// is the third fixture frame of the stack: [0] this function, [1] the method that called it,
// [2] the expression that called that method (std frames in between, e.g. a default
// `PartialOrd::lt` or `Into::into`, are skipped: cargo gives workspace files relative paths).
pub fn hit(marker: &str) {
    let bt = std::backtrace::Backtrace::force_capture().to_string();
    let sites: Vec<&str> = bt
        .lines()
        .filter_map(|l| l.trim().strip_prefix("at "))
        .filter(|p| !p.starts_with('/'))
        .collect();
    println!("HIT {marker} {}", sites.get(2).copied().unwrap_or("?"));
}
