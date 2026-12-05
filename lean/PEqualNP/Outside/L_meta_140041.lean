import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140041_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [5, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140041_aux

theorem PEqualNP.Outside.L_meta_140041 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17293822569102704640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140041_aux.witness, PEqualNP.Outside.L_meta_140041_aux.basis, by decide, ?_⟩
  decide +kernel
