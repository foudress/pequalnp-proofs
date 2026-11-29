import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74035

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [1, 9]⟩,
    ⟨GateOp.and, [10, 6]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [2, 14]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.or, [14, 11]⟩,
    ⟨GateOp.and, [15, 11]⟩,
    ⟨GateOp.or, [18, 13]⟩,
    ⟨GateOp.and, [17, 16]⟩,
    ⟨GateOp.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74035

open PEqualNP.Outside.L_meta_74035 in
theorem PEqualNP.Outside.L_meta_74035 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922465 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
