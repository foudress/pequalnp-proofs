import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73115

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [17, 13]⟩,
    ⟨GateOp.or, [18, 15]⟩,
    ⟨GateOp.and, [16, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_73115

open PEqualNP.Outside.L_meta_73115 in
theorem PEqualNP.Outside.L_meta_73115 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22660577 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
