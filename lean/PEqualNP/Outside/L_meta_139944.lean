import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139944_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [0, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139944_aux

theorem PEqualNP.Outside.L_meta_139944 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16924785651392506592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139944_aux.witness, PEqualNP.Outside.L_meta_139944_aux.basis, by decide, ?_⟩
  decide +kernel
