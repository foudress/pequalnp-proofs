import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170802_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170802_aux

theorem PEqualNP.Outside.L_meta_170802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70424793516617968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170802_aux.witness, PEqualNP.Outside.L_meta_170802_aux.basis, by decide, ?_⟩
  decide +kernel
