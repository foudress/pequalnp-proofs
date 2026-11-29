import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68894

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.or, [14, 12]⟩,
    ⟨GateOp.or, [7, 13]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [2, 15]⟩,
    ⟨GateOp.and, [3, 13]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.and, [5, 17]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.or, [22, 20]⟩,
    ⟨GateOp.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_68894

open PEqualNP.Outside.L_meta_68894 in
theorem PEqualNP.Outside.L_meta_68894 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7362289664 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
