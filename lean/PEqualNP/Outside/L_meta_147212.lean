import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147212_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147212_aux

theorem PEqualNP.Outside.L_meta_147212 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294959071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147212_aux.witness, PEqualNP.Outside.L_meta_147212_aux.basis, by decide, ?_⟩
  decide +kernel
