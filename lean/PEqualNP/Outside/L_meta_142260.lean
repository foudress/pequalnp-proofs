import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142260_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142260_aux

theorem PEqualNP.Outside.L_meta_142260 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153140206344077312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142260_aux.witness, PEqualNP.Outside.L_meta_142260_aux.basis, by decide, ?_⟩
  decide +kernel
