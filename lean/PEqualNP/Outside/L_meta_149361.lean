import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149361_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149361_aux

theorem PEqualNP.Outside.L_meta_149361 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215796829957573632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149361_aux.witness, PEqualNP.Outside.L_meta_149361_aux.basis, by decide, ?_⟩
  decide +kernel
