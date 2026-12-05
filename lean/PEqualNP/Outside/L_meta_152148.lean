import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152148_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 2]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152148_aux

theorem PEqualNP.Outside.L_meta_152148 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9268549457811603456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_152148_aux.witness, PEqualNP.Outside.L_meta_152148_aux.basis, by decide, ?_⟩
  decide +kernel
