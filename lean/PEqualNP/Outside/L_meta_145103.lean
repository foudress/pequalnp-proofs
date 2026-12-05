import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145103_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [8, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145103_aux

theorem PEqualNP.Outside.L_meta_145103 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859364629504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145103_aux.witness, PEqualNP.Outside.L_meta_145103_aux.basis, by decide, ?_⟩
  decide +kernel
