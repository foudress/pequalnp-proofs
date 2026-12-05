import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142490_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142490_aux

theorem PEqualNP.Outside.L_meta_142490 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12370169556725923839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142490_aux.witness, PEqualNP.Outside.L_meta_142490_aux.basis, by decide, ?_⟩
  decide +kernel
