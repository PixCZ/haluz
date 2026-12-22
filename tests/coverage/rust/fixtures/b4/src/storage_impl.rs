use crate::hit::hit;

pub struct Store;
impl Store {
    pub fn save(&self) { hit("Store.save") }
}
