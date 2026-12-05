import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140032_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140032_aux

theorem PEqualNP.Outside.L_meta_140032 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17726157138046219775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140032_aux.witness, PEqualNP.Outside.L_meta_140032_aux.basis, by decide, ?_⟩
  decide +kernel
