import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144483_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144483_aux

theorem PEqualNP.Outside.L_meta_144483 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17650997757264326896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144483_aux.witness, PEqualNP.Outside.L_meta_144483_aux.basis, by decide, ?_⟩
  decide +kernel
