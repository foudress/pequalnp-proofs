import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139338_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [0, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139338_aux

theorem PEqualNP.Outside.L_meta_139338 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574426966897500160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139338_aux.witness, PEqualNP.Outside.L_meta_139338_aux.basis, by decide, ?_⟩
  decide +kernel
