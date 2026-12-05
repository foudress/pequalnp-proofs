import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142329_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 8]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142329_aux

theorem PEqualNP.Outside.L_meta_142329 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480567646909042 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142329_aux.witness, PEqualNP.Outside.L_meta_142329_aux.basis, by decide, ?_⟩
  decide +kernel
