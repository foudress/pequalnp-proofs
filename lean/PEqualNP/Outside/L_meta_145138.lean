import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145138_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145138_aux

theorem PEqualNP.Outside.L_meta_145138 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1249185942637772799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145138_aux.witness, PEqualNP.Outside.L_meta_145138_aux.basis, by decide, ?_⟩
  decide +kernel
