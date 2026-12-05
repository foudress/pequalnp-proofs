import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158792_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158792_aux

theorem PEqualNP.Outside.L_meta_158792 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57170313032703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158792_aux.witness, PEqualNP.Outside.L_meta_158792_aux.basis, by decide, ?_⟩
  decide +kernel
