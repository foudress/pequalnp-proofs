import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80142

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.and, [5, 11]⟩,
    ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.or, [22, 19]⟩,
    ⟨GateOp.or, [23, 3]⟩,
    ⟨GateOp.or, [24, 20]⟩,
    ⟨GateOp.or, [25, 21]⟩], 26⟩

end PEqualNP.Outside.L_meta_80142

open PEqualNP.Outside.L_meta_80142 in
theorem PEqualNP.Outside.L_meta_80142 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34930042682 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
