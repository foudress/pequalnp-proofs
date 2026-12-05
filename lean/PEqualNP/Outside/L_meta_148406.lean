import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148406_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [10, 4]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148406_aux

theorem PEqualNP.Outside.L_meta_148406 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739383605261107 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148406_aux.witness, PEqualNP.Outside.L_meta_148406_aux.basis, by decide, ?_⟩
  decide +kernel
