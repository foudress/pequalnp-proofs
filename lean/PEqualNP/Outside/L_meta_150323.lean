import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150323_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150323_aux

theorem PEqualNP.Outside.L_meta_150323 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (227384158637774 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150323_aux.witness, PEqualNP.Outside.L_meta_150323_aux.basis, by decide, ?_⟩
  decide +kernel
