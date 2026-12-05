import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149482_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [7, 7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149482_aux

theorem PEqualNP.Outside.L_meta_149482 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608443184335770999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149482_aux.witness, PEqualNP.Outside.L_meta_149482_aux.basis, by decide, ?_⟩
  decide +kernel
