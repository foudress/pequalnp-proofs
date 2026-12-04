import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142275_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142275_aux

theorem PEqualNP.Outside.L_meta_142275 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348130678213967872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142275_aux.witness, PEqualNP.Outside.L_meta_142275_aux.basis, by decide, ?_⟩
  decide +kernel
