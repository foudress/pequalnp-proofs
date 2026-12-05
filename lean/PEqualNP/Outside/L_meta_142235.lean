import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142235_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142235_aux

theorem PEqualNP.Outside.L_meta_142235 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263507694186188 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_142235_aux.witness, PEqualNP.Outside.L_meta_142235_aux.basis, by decide, ?_⟩
  decide +kernel
