import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152273_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152273_aux

theorem PEqualNP.Outside.L_meta_152273 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158509299511328767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_152273_aux.witness, PEqualNP.Outside.L_meta_152273_aux.basis, by decide, ?_⟩
  decide +kernel
