import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68752

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [12, 1]⟩,
    ⟨GateOp.and, [13, 6]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.or, [12, 3]⟩,
    ⟨GateOp.or, [16, 5]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.and, [19, 9]⟩,
    ⟨GateOp.or, [19, 1]⟩,
    ⟨GateOp.or, [21, 4]⟩,
    ⟨GateOp.and, [22, 10]⟩,
    ⟨GateOp.or, [16, 1]⟩,
    ⟨GateOp.or, [24, 4]⟩,
    ⟨GateOp.and, [25, 11]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [27, 18]⟩,
    ⟨GateOp.or, [28, 20]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_68752

open PEqualNP.Outside.L_meta_68752 in
theorem PEqualNP.Outside.L_meta_68752 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30880291941 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
