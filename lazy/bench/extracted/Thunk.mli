
module Thunk :
 sig
  type 'x thunk = 'x Lazy.t
 end
