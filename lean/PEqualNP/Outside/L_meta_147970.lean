import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147970_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147970_aux

theorem PEqualNP.Outside.L_meta_147970 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148895634466603008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147970_aux.witness, PEqualNP.Outside.L_meta_147970_aux.basis, by decide, ?_⟩
  decide +kernel
