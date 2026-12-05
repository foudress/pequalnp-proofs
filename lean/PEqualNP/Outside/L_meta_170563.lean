import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170563_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170563_aux

theorem PEqualNP.Outside.L_meta_170563 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723342321153496320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170563_aux.witness, PEqualNP.Outside.L_meta_170563_aux.basis, by decide, ?_⟩
  decide +kernel
