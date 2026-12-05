import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157341_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157341_aux

theorem PEqualNP.Outside.L_meta_157341 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213827046135125 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157341_aux.witness, PEqualNP.Outside.L_meta_157341_aux.basis, by decide, ?_⟩
  decide +kernel
