import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139524_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [3, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139524_aux

theorem PEqualNP.Outside.L_meta_139524 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18431262713763659720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139524_aux.witness, PEqualNP.Outside.L_meta_139524_aux.basis, by decide, ?_⟩
  decide +kernel
