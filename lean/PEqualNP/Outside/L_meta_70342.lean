import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70342

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.or, [5, 11]⟩,
    ⟨GateOp.or, [13, 4]⟩,
    ⟨GateOp.not, [12]⟩,
    ⟨GateOp.and, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_70342

open PEqualNP.Outside.L_meta_70342 in
theorem PEqualNP.Outside.L_meta_70342 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15830112 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
