import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147585_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147585_aux

theorem PEqualNP.Outside.L_meta_147585 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (859832319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147585_aux.witness, PEqualNP.Outside.L_meta_147585_aux.basis, by decide, ?_⟩
  decide +kernel
