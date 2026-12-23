module
public import Quad.Tensor

set_option autoImplicit false
@[expose] public noncomputable section
namespace Quad

variable {I J : Type}

def tripleArray (B : T3 I J) : T3 (I ⊕ (I ⊕ I)) (J ⊕ J)
  | .inl i, .inl j, .inl k => B i j k
  | .inr (.inl i), .inr j, .inr k => B i j k
  | .inr (.inr i), .inl j, .inr k => B i j k
  | .inr (.inr i), .inr j, .inl k => B i j k
  | _, _, _ => 0

end Quad
