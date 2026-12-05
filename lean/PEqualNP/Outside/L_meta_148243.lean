import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148243_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148243_aux

theorem PEqualNP.Outside.L_meta_148243 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (73015558161 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148243_aux.witness, PEqualNP.Outside.L_meta_148243_aux.basis, by decide, ?_⟩
  decide +kernel
