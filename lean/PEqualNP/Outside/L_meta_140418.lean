import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140418_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140418_aux

theorem PEqualNP.Outside.L_meta_140418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675837809698275087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140418_aux.witness, PEqualNP.Outside.L_meta_140418_aux.basis, by decide, ?_⟩
  decide +kernel
