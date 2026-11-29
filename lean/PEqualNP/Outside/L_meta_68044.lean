import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68044

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [9, 7]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.or, [15, 10]⟩,
    ⟨GateOp.and, [3, 16]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [22, 20]⟩,
    ⟨GateOp.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_68044

open PEqualNP.Outside.L_meta_68044 in
theorem PEqualNP.Outside.L_meta_68044 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15146721408 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
