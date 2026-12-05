import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147446_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147446_aux

theorem PEqualNP.Outside.L_meta_147446 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5836472698242334720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147446_aux.witness, PEqualNP.Outside.L_meta_147446_aux.basis, by decide, ?_⟩
  decide +kernel
