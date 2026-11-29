import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73723

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [12, 6]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.and, [14, 16]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [20, 17]⟩,
    ⟨GateOp.or, [21, 19]⟩], 22⟩

end PEqualNP.Outside.L_meta_73723

open PEqualNP.Outside.L_meta_73723 in
theorem PEqualNP.Outside.L_meta_73723 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624291 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
