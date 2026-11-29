import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80568

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [14, 7]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [13, 16]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [4, 21]⟩,
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.and, [23, 11]⟩,
    ⟨GateOp.or, [17, 20]⟩,
    ⟨GateOp.or, [25, 22]⟩,
    ⟨GateOp.or, [26, 24]⟩], 27⟩

end PEqualNP.Outside.L_meta_80568

open PEqualNP.Outside.L_meta_80568 in
theorem PEqualNP.Outside.L_meta_80568 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67752555168 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
