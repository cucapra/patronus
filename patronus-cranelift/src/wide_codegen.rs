use cranelift::{codegen::ir, prelude::*};

pub(super) struct CLBitV(Vec<Value>);

impl CLBitV {
    pub(crate) fn single(v: Value) -> Self {
        CLBitV(vec![v])
    }
}

impl TryFrom<&CLBitV> for Value {
    type Error = &'static str;
    fn try_from(value: &CLBitV) -> Result<Self, Self::Error> {
        assert_eq!(value.0.len(), 1);
        Ok(value.0[0])
    }
}

// procedure for accessing a unary arg given a CLBitV
macro_rules! uny {
    ($bitv: expr) => {
        std::convert::TryInto::<Value>::try_into((&$bitv)).unwrap()
    };
}

impl Clone for CLBitV {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}
