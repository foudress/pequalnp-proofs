import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149558_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149558_aux

theorem PEqualNP.Outside.L_meta_149558 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348147033193643983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_149558_aux.witness, PEqualNP.Outside.L_meta_149558_aux.basis, by decide, ?_⟩
  decide +kernel
