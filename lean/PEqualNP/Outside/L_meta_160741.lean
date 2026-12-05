import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160741_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160741_aux

theorem PEqualNP.Outside.L_meta_160741 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427651397419136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_160741_aux.witness, PEqualNP.Outside.L_meta_160741_aux.basis, by decide, ?_⟩
  decide +kernel
