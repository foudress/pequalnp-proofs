import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140570_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 5]⟩], 7⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140570_aux

theorem PEqualNP.Outside.L_meta_140570 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073692774400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140570_aux.witness, PEqualNP.Outside.L_meta_140570_aux.basis, by decide, ?_⟩
  decide +kernel
