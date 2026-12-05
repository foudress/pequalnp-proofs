import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170321_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [10, 1]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170321_aux

theorem PEqualNP.Outside.L_meta_170321 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987177093408345292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170321_aux.witness, PEqualNP.Outside.L_meta_170321_aux.basis, by decide, ?_⟩
  decide +kernel
