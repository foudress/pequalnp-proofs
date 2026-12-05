import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144492_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [8, 1]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144492_aux

theorem PEqualNP.Outside.L_meta_144492 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756269338444955648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144492_aux.witness, PEqualNP.Outside.L_meta_144492_aux.basis, by decide, ?_⟩
  decide +kernel
